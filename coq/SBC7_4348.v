(* SBC7_4348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_00 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RB_0LE1RF_1LA1LC_0RD0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LB_0RE1LF_1RA1RC_0LD0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_01 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RB_0LE1RF_1LA1LC_1LA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LB_0RE1LF_1RA1RC_1RA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RB_0LE1RF_1RB1LC_1LA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LB_0RE1LF_1LB1RC_1RA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4348_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RF_0LE0RE_1RA1LF_0RA0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RF_1LE0LB_1RF1LA_1LB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LF_1RE0RB_1LF1RA_1RB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RF_1LE0LB_1RF1LA_1LB0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LF_1RE0RB_1LF1RA_1RB0LF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RF_1LE0LB_1RF1LA_1LB0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LF_1RE0RB_1LF1RA_1RB0LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4348_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RF_1LE0LB_1RF1LA_1LB0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LF_1RE0RB_1LF1RA_1RB0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4348_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RG_0LE---_0LF0LB_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LG_0RE---_0RF0RB_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_4348_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_4348_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_4348_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_4348_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4348_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RC_1LE1RB_1LF0LE_1RA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1LD0LC_1RE1LB_1RF0RE_1LA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4348_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
