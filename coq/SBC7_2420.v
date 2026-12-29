(* SBC7_2420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2420_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF0LC_1LD1LF_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2420_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF0LC_1LD1RB_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2420_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF0LC_1RF1LA_0LB0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2420_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF1RA_1LA0LA_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2420_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF1RA_1LA0LD_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2420_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF1RA_1LA0LG_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2420_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF1RA_1LA1LF_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2420_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1RF1RA_1LA1RB_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=111011 d1a=11 *)
Lemma sbc7_2420_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_0LA1LE_1LF0RA_1LC1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;1] [1;1;1;0;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_2420_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1LE0LD_0LA0RF_0RA1RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_2420_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1LE0LD_0LA0RF_0RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_2420_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1LE0LD_0LA0RF_0RA1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_2420_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1LE0LD_0LA0RF_0RG1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_2420_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_2420_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1RC0LE_1LC0LD_1RA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LF_1LC0RE_1RC0RD_1LA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.
