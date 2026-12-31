(* SBC7_20186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20186_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_0LF0RE_---1LD_1LB0LC_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20186_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_0LF0RE_---1LD_1LB0LC_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20186_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RC0LE_1LG0LF_1LD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20186_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RC0LE_1LG0LF_1LD---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20186_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20186_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_0RD1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_0LD1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20186_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1LB1LB_0RA---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1RB1RB_0LA---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20186_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1LB1LB_0RA---_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1RB1RB_0LA---_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20186_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1LB1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1RB1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_20186_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RG_0LE0RA_1LF1RE_0LB0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20186_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20186_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20186_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RD_0RF0LE_1LA1LD_1RC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20186_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RF_0RF0LE_1LA1LD_0RB1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20186_14 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD1RE_1RF1LC_---0LD_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
