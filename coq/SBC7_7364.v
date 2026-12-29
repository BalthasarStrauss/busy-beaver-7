(* SBC7_7364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7364_00 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7364_01 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG0LB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG0RB_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7364_02 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG0LB_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG0RB_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7364_03 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG0LB_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG0RB_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7364_04 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG1LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG1RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7364_05 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1RG0LB_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1LG0RB_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7364_06 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LF_0RG0LE_1RA0RC_1RD0LD_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7364_07 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LF_1RE0RD_1RA0RC_1LG1RF_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7364_08 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LF_1RE0RD_1RA0RC_1LG1RF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7364_09 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0RA_1LF1RE_1RC0RG_0LG1LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0LA_1RF1LE_1LC0LG_0RG1RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_7364_10 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1LD0LG_0LG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_7364_11 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1LD0LG_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_7364_12 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1LD0LG_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_7364_13 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RF_1RE1RD_1RA1RC_1LD0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7364_14 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RG_1RA1RE_1RF1LG_0RD0RC_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
