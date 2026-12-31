(* SBC7_14805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14805_00 : ~halts (TM_from_str "1RB0RE_0LC0LA_1LD0LC_1LE0LF_0RF1RD_1LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RA_1RD0RC_1RE0RF_0LF1LD_1RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14805_01 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RB0LD_1RE0LE_0RF0LE_1RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14805_02 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RB0LD_1RE0LE_0RF0RG_1RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14805_03 : ~halts (TM_from_str "1RB0RE_0LC0LB_---1RD_0LA0RA_1LF1RE_1LG1LD_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_---1LD_0RA0LA_1RF1LE_1RG1RD_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_04 : ~halts (TM_from_str "1RB0RE_0LC0LB_0LD1LC_1RD1RA_0RF0RD_1LE1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14805_05 : ~halts (TM_from_str "1RB0RE_0LC0LB_0LG1LD_0RD1RA_0RF---_1LB0RC_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_0RG1RD_0LD1LA_0LF---_1RB0LC_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_14805_06 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RD1LB_0RA---_0RF---_1RC1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0;1;0] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_07 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_0RG0RF_---1RA_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_08 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_0RG0RF_---1RA_1LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_09 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_0RG0RF_---1RA_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_10 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_1RG1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_11 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_12 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_1RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_13 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RE1RA_1RF0RD_1RG1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14805_14 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RE1RA_1RF0RD_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
