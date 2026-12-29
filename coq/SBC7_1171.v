(* SBC7_1171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1171_00 : ~halts (TM_from_str "1RB0LB_0LC---_1RG1RD_0LE1RG_0RB1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LG1LD_0RE1LG_0LB1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1171_01 : ~halts (TM_from_str "1RB0LB_0LC0LB_1LG1LD_0RE---_1RF1LE_1LA0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RB_1RG1RD_0LE---_1LF1RE_1RA0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1171_02 : ~halts (TM_from_str "1RB0LB_0LC0LB_1LG1LD_1RE0RG_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RB_1RG1RD_1LE0LG_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1171_03 : ~halts (TM_from_str "1RB0LB_0LC0LB_1LG1LD_1RE1LD_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RB_1RG1RD_1LE1RD_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1171_04 : ~halts (TM_from_str "1RB0LB_0LC0LB_1LG1LD_1RE1RB_1LA0RF_0RD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RB_1RG1RD_1LE1LB_1RA0LF_0LD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1171_05 : ~halts (TM_from_str "1RB0LB_0LC0LC_1LF0RD_0RE---_1LC0RF_0LG1RA_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_1RF0LD_0LE---_1RC0LF_0RG1LA_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_1171_06 : ~halts (TM_from_str "1RB0LB_0LC0LC_1LF1RD_0RE---_1RC0RG_0LA1LC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_1RF1LD_0LE---_1LC0LG_0RA1RC_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_1171_07 : ~halts (TM_from_str "1RB0LB_0LC0LC_1LF1RD_0RE---_1RC0RG_1LA1LC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_1RF1LD_0LE---_1LC0LG_1RA1RC_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_1171_08 : ~halts (TM_from_str "1RB0LB_0LC0LC_1LF1RD_0RE---_1RC0RG_1LA1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_1RF1LD_0LE---_1LC0LG_1RA1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1171_09 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LF0RD_0RE0RE_1LB1RA_1RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_0RF0LD_0LE0LE_1RB1LA_1LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1171_10 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LF0RD_0RE0RE_1LB1RA_1RG1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_0RF0LD_0LE0LE_1RB1LA_1LG1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1171_11 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA0RB_1RA1RE_0RF---_0RG1RC_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1171_12 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA0RB_1RC1RE_0RF---_0RG1RC_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1171_13 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LC_0RE1RD_1RG0RF_1LB---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RC_0LE1LD_1LG0LF_1RB---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1171_14 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LD_1LE1RF_1RB1LB_0RG---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RD_1RE1LF_1LB1RB_0LG---_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
