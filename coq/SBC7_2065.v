(* SBC7_2065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LG---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RG---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LG---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF0LB_1RB0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2065_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF0LB_1RB0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF0LC_1RB0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF0LC_1RB0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2065_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF1RA_0LE0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF1RA_1RB0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2065_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0RG_1RF1RA_1RB0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2065_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB1RB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB1RB_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2065_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB1RB_1RF1RG_0LE0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB1RB_1RF1RG_1RB0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2065_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB1RB_1RF1RG_1RB0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
