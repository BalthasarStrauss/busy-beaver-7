(* SBC7_4535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_00 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RA_1RE0RF_0LF---_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_01 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RA_1RE0RF_1LF---_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4535_02 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RF_0RE0RB_1RF0LG_0LG---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4535_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB0RD_1RE1RF_0LF0RB_1LA1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4535_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB1LA_1LE0RA_1LF---_1LA0LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB1RA_1RE0LA_1RF---_1RA0RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4535_05 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LC0RD_1RE1RF_0LF0RB_1LA1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD---_1RE0LE_1LA0RF_0RB1LA_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_07 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD---_1RE0LE_1LA0RF_0RB1LA_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_08 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD---_1RE0LE_1LA0RF_0RB1LA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4535_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD0LA_1RF1LE_1LC1LD_0RE0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD0RA_1LF1RE_1RC1RD_0LE0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4535_10 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD0LA_1RF1LE_1LC1RF_0RE0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD0RA_1LF1RE_1RC1LF_0LE0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4535_11 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB---_1LF1RE_0RD0LG_0LA0LF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB---_1RF1LE_0LD0RG_0RA0RF_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4535_12 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB---_1LF1RE_0RD1RF_0LA0LF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB---_1RF1LE_0LD1LF_0RA0RF_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4535_13 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0LG_0LA1LE_0LF---_1LA1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0RG_0RA1RE_0RF---_1RA1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4535_14 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0LG_0LA1LE_0LF---_1LC1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0RG_0RA1RE_0RF---_1RC1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
