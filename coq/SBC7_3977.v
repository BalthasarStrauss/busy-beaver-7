(* SBC7_3977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3977_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1RG_---0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA1LG_---0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3977_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1RG_1RB0LF_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA1LG_1LB0RF_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3977_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1RD_0LA1LE_---0LF_1LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1LD_0RA1RE_---0RF_1RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3977_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RG0LD_0RE1LA_0RF---_1LE0LC_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LG0RD_0LE1RA_0LF---_1RE0RC_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3977_04 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_0LF0RE_1LF1RB_1LG0RA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_0RF0LE_1RF1LB_1RG0LA_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3977_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_1LD0RE_1LF1RB_1LG0RA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_1RD0LE_1RF1LB_1RG0LA_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3977_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_1LD0RE_1LF1RB_1LG1RD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_1RD0LE_1RF1LB_1RG1LD_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3977_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_1RG0RE_1LF1RB_0LD0RA_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_1LG0LE_1RF1LB_0RD0LA_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3977_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LE1LD_0RB---_1RD1LF_1LG0LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RE1RD_0LB---_1LD1RF_1RG0RC_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3977_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA0LD_0LE---_1LF1RG_0LC0LB_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA0RD_0RE---_1RF1LG_0RC0RB_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3977_10 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD0RC_1RE1RF_0RB0RA_0LG---_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3977_11 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE0LD_1LC0LD_1RG1RF_1RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3977_12 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE0LD_1LC0LD_1RG1RF_1RG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3977_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE0LD_1RA1LF_1RD0RA_0LB1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3977_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE1LD_0RB0RA_1RD1RF_0LG---_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
