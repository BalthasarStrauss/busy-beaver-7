(* SBC7_8108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8108_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD0RD_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0LD0LD_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8108_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD0RG_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0LD0LG_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8108_02 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LB0RD_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RB0LD_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_8108_03 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE0LG_1LA1LE_1RF0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE0RG_1RA1RE_1LF0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_8108_04 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE0RD_1LA1LE_1RF0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE0LD_1RA1RE_1LF0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_8108_05 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE0RD_1LA1LE_1RF0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE0LD_1RA1RE_1LF0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_8108_06 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE1RF_1LA1LE_1RF0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE1LF_1RA1RE_1LF0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_8108_07 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE1RF_1LA1LE_1RF0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE1LF_1RA1RE_1LF0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA0LD_1LA0RG_1RC0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8108_09 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA0RE_1LA0LC_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_10 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA0RG_1LA---_1RA0RB_0LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_11 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA1RE_1LA0LG_1RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_12 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA1RG_1LA---_1RA0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_13 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA1RG_1LA---_1RA0RB_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8108_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA1RG_1LA0LD_1RA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
