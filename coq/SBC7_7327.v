(* SBC7_7327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_7327_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA0RB_1RA0RF_1LF0LG_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7327_01 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1RD_1LF1LE_0RG0LD_1RF1RA_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7327_02 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD0LD_1LA1LF_0RB1RE_0LG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD0RD_1RA1RF_0LB1LE_0RG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_7327_03 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LE0LD_1LA0RA_1RF0LG_0RB1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7327_04 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LE0LD_1RA1LA_1RF0LG_0RB0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_05 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LF1RD_0RB0LB_0RD1LG_0LA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RF1LD_0LB0RB_0LD1RG_0RA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7327_06 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LE_0RB0LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RE_0LB0RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_07 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LE_0RB0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RE_0LB0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_08 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LE_1LE0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RE_1RE0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LF_0RB0LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RF_0LB0RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_10 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LF_0RB0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RF_0LB0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_11 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LF_0RB0RE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RF_0LB0LE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LF_1LB0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RF_1RB0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7327_13 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1RD_---0LB_0RF1LF_1LE0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1LD_---0RB_0LF1RF_1RE0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7327_14 : ~halts (TM_from_str "1RB1LB_1LC1RE_0RF1LD_1LA0LG_1LF0RE_1RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0LF1RD_1RA0RG_1RF0LE_1LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
