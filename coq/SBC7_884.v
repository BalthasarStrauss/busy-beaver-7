(* SBC7_884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_884_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LE1RD_0LF0LE_1RF1LC_0RB0RF_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_884_01 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_0LE0RA_1LB1LF_0RA0LC_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_0RE0LA_1RB1RF_0LA0RC_0LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_884_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_1RE1LF_0RD1RA_1RE0LC_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_1LE1RF_0LD1LA_1LE0RC_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_884_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_1RE1LF_0RD1RA_1RE0LC_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_1LE1RF_0LD1LA_1LE0RC_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD0LD_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1LC_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1LD_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1RF_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1RG_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_884_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RD0LE_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RD0LE_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_884_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RD0LE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_884_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RE0LE_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_884_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RE0LE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
