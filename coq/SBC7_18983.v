(* SBC7_18983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18983_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LD_0RE1LF_1LB---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18983_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LD_1RE1LF_0LD---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_02 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LD_1RE1LF_1LA0LF_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_03 : ~halts (TM_from_str "1RB0RE_0LB0LC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_04 : ~halts (TM_from_str "1RB0RE_0LB0RC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18983_05 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD---_1LA0RG_1LF0LE_1RD0LG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD---_1RA0LG_1RF0RE_1LD0RG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18983_06 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LG_1LA0RG_1LC0LF_1LC---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RG_1RA0LG_1RC0RF_1RC---_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_07 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_08 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18983_09 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD0LC_1RA0LE_1LC1RF_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_10 : ~halts (TM_from_str "1RB0RE_0LB1RC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_11 : ~halts (TM_from_str "1RB0RE_0LB1RC_1LD1RF_0LF0RA_0RC0RG_1RE0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_12 : ~halts (TM_from_str "1RB0RE_0LC---_0LE0LD_1RE0RB_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_13 : ~halts (TM_from_str "1RB0RE_0LC---_0LE0RD_1RE0RB_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18983_14 : ~halts (TM_from_str "1RB0RE_0LC---_0LE1LD_1RE0RB_0RG1LF_0LD0RA_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
