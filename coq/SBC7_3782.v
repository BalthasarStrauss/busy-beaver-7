(* SBC7_3782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3782_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_0RE---_0RF1RD_1LB1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3782_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_0RE1LB_1LF1RG_0RD---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3782_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_1RE1LC_1LA0RA_1LC---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RG0LD_1LE1RC_1RA0LA_1RC---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3782_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LG0RD_1RE1LC_1LA0RA_1LC---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RG0LD_1LE1RC_1RA0LA_1RC---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3782_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RD1LB_1LE0RG_1RE0RF_1LB1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3782_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RD1RC_1LE0RE_0LA0RB_1LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0LD1LC_1RE0LE_0RA0LB_1RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3782_06 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RE0RD_1RE0LB_0LF0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0LE0LD_1LE0RB_0RF0LA_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3782_07 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RF1RD_1RE---_0RB0RD_1LG0LF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3782_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_0RF1RD_1RE---_0RB0RD_1LG1RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3782_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD0RD_1RE0LB_0LF0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD0LD_1LE0RB_0RF0LA_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3782_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_0LE1RC_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_0RE1LC_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3782_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_0LE1RC_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_0RE1LC_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_3782_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_0LF1RC_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_0RF1LC_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_3782_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_0LF1RC_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_0RF1LC_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3782_14 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_1LF1RC_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_1RF1LC_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.
