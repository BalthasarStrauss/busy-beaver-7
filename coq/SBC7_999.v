(* SBC7_999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_999_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1LF1LE_0RG0LD_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1RF1RE_0LG0RD_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_999_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1LF1LE_1LD0LD_1LA0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1RF1RE_1RD0RD_1RA0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_999_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_0RB0LE_0LF1RE_1RA1LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_999_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_0RB0LE_0LF1RE_1RA1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_999_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_0RG1LE_0LD1LF_0LG1LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LD_0LG1RE_0RD1RF_0RG1RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_999_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_0RE0LD_0LF1LB_1LD0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_999_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LA_1LE0RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_999_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LB_1LE0RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_999_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LB_1LE0RA_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_999_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LC_1LE0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_999_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LC_1LE0RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_999_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LC_1LE0RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_999_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1RF0LC_0RD1LC_1LE0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_999_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_999_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
