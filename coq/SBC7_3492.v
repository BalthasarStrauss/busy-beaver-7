(* SBC7_3492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0LA1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0RA1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0RF1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_---0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RB0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RG0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3492_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0RE0RG_0RC1LF_0LA1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3492_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3492_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3492_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3492_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3492_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC1RD_0RG1LB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3492_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC1RD_0RG1LB_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3492_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA0RB_0RC0LB_0RD1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3492_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA0RB_0RC0LB_0RD1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
