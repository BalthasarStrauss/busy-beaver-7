(* SBC7_1940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1940_00 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1940_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RF_1RB0RG_0RD0LA_1RE---_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1940_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RG_0RB---_1LF0LA_1RB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD0LG_0LB---_1RF0RA_1LB0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1940_03 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RE_0LE0RA_1RB0RF_0LC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1940_04 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RG1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1940_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1RA_0LF0LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1LA_0RF0RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1940_06 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RG_0LE---_0LG0RF_0LE0RA_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_1940_07 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RG_1LB1LE_0LF0LA_1LD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LG_1RB1RE_0RF0RA_1RD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_1940_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RG_1LB1LE_0LF0LA_1RE1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LG_1RB1RE_0RF0RA_1LE1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1940_09 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD---_1RE1RG_0RF0LA_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD---_1LE1LG_0LF0RA_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1940_10 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LC_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1940_11 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RG_1LE---_1LA0RB_0RE0LA_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1940_12 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RG_1LE---_1LA0RB_0RE0LA_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1940_13 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD1RF_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1940_14 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0RG_0RE---_1RB1LF_1LE0LA_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD0LG_0LE---_1LB1RF_1RE0RA_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
