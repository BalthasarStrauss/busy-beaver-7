(* SBC7_4312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_00 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RE0LD_1RA1LA_1LF---_1RC0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RE0LD_1RC1LA_1LF---_1RC0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RE0LD_1RE1LA_1LF---_1RC0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_4312_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RF0LD_1LA1LF_1LD1RA_1LE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0LF0RD_1RA1RF_1RD1LA_1RE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_4312_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RG0LD_1LA1LF_1LD1RA_---0LC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0LG0RD_1RA1RF_1RD1LA_---0RC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_05 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_0LB---_1LF0RD_0RE0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_06 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_0RE0RG_1LD0RF_0LB---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_0RE0RG_1LD1RF_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_0LB---_1LF0RD_0RE0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_0RE0RG_1LD0RF_0LB---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_0RE0RG_1LD1RF_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4312_11 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0LB---_1LF0RD_0RE0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4312_12 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0LE0RF_1LC0LB_1RC1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_0RE0LF_1RC0RB_1LC1LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4312_13 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0RB0LA_1RF---_1LD0RD_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4312_14 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0RB0LA_1RF---_1LD0RD_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
