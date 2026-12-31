(* SBC7_12278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12278_00 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD0RD_0LE1RB_0RF1LC_0LA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_1RD0LD_0RE1LB_0LF1RC_0RA---_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12278_01 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RA_0RE---_0RC1LF_0LA0RB_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12278_02 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RA_0RE---_0RC1LF_0LA0RB_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_12278_03 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RB_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12278_04 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD0LB_0RE---_1LF1RA_0LA0RB_1LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12278_05 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_12278_06 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1RC_1RE---_0LF0LA_1LB1RF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12278_07 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1RD_0RE---_1LF1RA_0LA0RB_1LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12278_08 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1RE_1LE1RG_0RF0LC_0LA0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12278_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD---_1LE0LB_1LF1LE_1RB0LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD---_1RE0RB_1RF1RE_1LB0RB_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12278_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD---_1LE0LB_1LF1LE_1RB0LB_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD---_1RE0RB_1RF1RE_1LB0RB_1RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12278_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD0LF_1LE0LB_0RF1LC_1LD1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD0RF_1RE0RB_0LF1RC_1RD1RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12278_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1LC_1RE1RD_1RF0LC_0LE1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_12278_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE0LF_0RD0LD_1RA0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12278_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LB_0LE1RA_1RD0LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
