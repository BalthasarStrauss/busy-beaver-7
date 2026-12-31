(* SBC7_14980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_00 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_02 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14980_03 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_04 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_05 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF0LD_0LE0RD_1RC1LB_1LA1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LF0RD_0RE0LD_1LC1RB_1RA1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_06 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RG1LD_0LE0RB_1RF0LB_1LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LG1RD_0RE0LB_1LF0RB_1RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14980_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_09 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD0LD_0RE0LB_1LB1RE_1RC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_10 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LB_0RE1LD_1LB1RC_0LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_11 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LB_0RE1LG_1LB1RC_0LB---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_12 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RG0LD_0RE1LB_1LF1RC_0RD---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14980_13 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RG0LD_0RE1LB_1LF1RC_0RD---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14980_14 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RE1LD_1LE0RA_0RA1LF_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LB_1LE1RD_1RE0LA_0LA1RF_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
