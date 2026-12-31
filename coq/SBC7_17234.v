(* SBC7_17234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001011 d1a=- *)
Lemma sbc7_17234_00 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0RD_1RC0LE_1LF1RA_1LG0LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_01 : ~halts (TM_from_str "1RB1RG_0LC---_1RE1LD_0LE0RG_1RF0LF_0RA0LF_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RE1LD_0LE0RG_1RF0LF_0RA1RD_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17234_03 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_17234_04 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_17234_05 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17234_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_07 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LD0RC_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_0RD0LC_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17234_08 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LD0RC_1RE0LG_1RF---_1LB1LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_0RD0LC_1LE0RG_1LF---_1RB1RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17234_09 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LF0RD_1RE0LC_1LF1RB_0RD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_0RF0LD_1LE0RC_1RF1LB_0LD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17234_10 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LF0RD_1RE0LC_1LF1RB_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_0RF0LD_1LE0RC_1RF1LB_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_11 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF0LD_0RE0LD_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_12 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF0LD_0RE0LG_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_13 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF0LD_0RE1LB_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17234_14 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF0LD_0RE1RB_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
