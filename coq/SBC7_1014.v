(* SBC7_1014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1014_00 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LF_1RE1RA_0LF0RG_1RB1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LG_1LG1RE_1RC0RF_0RG0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RG_1RG1LE_1LC0LF_0LG0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_02 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LG_1LG1RE_1RC0RF_1RB0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RG_1RG1LE_1LC0LF_1LB0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LG_1LG1RE_1RC0RF_1RE0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RG_1RG1LE_1LC0LF_1LE0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_1014_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LC0LB_0RF0LG_1RG1RC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_0RC0RB_0LF0RG_1LG1LC_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1014_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LF0LC_1RF0RE_0RA1RG_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1014_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_1LF0RC_0RD0RF_0LG1LA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_1RF0LC_0LD0LF_0RG1RA_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1014_07 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_1LG1LE_0LA0LG_1RC1RF_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LF_1RG1RE_0RA0RG_1LC1LF_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1014_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_1LG1RE_1LB0LE_1RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1014_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_1RG1RE_1LB0LE_1RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1014_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0LE0LD_1LF0RE_0LC1LA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0RE0RD_1RF0LE_0RC1RA_1LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1014_11 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_0RA0LE_1LC1RE_0LD0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_0LA0RE_1RC1LE_0RD0LG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_12 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LG1LA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RG1RA_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_13 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LG1LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RG1RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1014_14 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1LF_1LC1RE_0RF0RD_1LG1LA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB1RF_1RC1LE_0LF0LD_1RG1RA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
