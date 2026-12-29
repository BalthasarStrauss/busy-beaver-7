(* SBC7_8149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8149_00 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RF_1LE0LA_0LC0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LF_1RE0RA_0RC0RB_0LG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8149_01 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RF_1LE0LA_0RD0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LF_1RE0RA_0LD0RB_0LG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8149_02 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RF_1LE0LA_1LA0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LF_1RE0RA_1RA0RB_0LG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8149_03 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RG_1LE0LA_0RF0LB_---1RB_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LG_1RE0RA_0LF0RB_---1LB_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_04 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LD_0RF0LB_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_05 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_0RF0LB_1RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8149_06 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_1RF0LA_1RC0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8149_07 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_1RF0LB_1RC0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8149_08 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0RE_0RF0RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_09 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0RE_0RF0RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_10 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0RF_0RD0RG_0RC0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_11 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0RF_0RD1RG_0RC0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8149_12 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8149_13 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA1LG_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8149_14 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA1RE_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
