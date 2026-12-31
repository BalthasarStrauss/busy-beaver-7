(* SBC7_11794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11794_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB1LD_0LE0LG_0RA1LB_0LC0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LB1RD_0RE0RG_0LA1RB_0RC0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11794_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB1LD_0LE0LG_0RA1LB_1LB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LB1RD_0RE0RG_0LA1RB_1RB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_---0RA_0LA0LB_0RG0RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_---0RA_0LB0LB_0RG0RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_---0RA_0LG0LB_0RG0RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11794_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE1LD_0LB1LE_1RG0LB_0RE---_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RF0LD_1LE---_1RB0LG_1LA1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LF0RD_1RE---_1LB0RG_1RA1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RF1LD_0RD0LE_1LC0RG_0LE0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11794_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RF1LD_0RD0LE_1LC0RG_1LE0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11794_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA0RE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11794_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11794_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA1RD_1LE1LC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11794_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA1RD_1LE1LC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11794_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA1RG_0LA1LC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=101 d1a=- *)
Lemma sbc7_11794_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RF_1LF0LC_1RB0LD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LF_1RF0RC_1LB0RD_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.
