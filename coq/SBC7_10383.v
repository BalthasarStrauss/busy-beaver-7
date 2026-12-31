(* SBC7_10383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_10383_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE0LD_1LE1RG_1LA---_0RD0RB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE0RD_1RE1LG_1RA---_0LD0LB_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10383_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE0RD_0RB0LE_1LA1LB_1RC1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10383_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LF1RD_0LE1RE_1LB0LC_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RF1LD_0RE1LE_1RB0RC_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10383_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_0LE---_1LF1LA_0RA0RG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_0RE---_1RF1RA_0LA0LG_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_10383_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_1LE1LB_1LA1LB_0LC1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_1RE1RB_1RA1RB_0RC1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_10383_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_1LE1LB_1LA1LB_0LF1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_1RE1RB_1RA1RB_0RF1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10383_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_1LE1LB_1LA1LB_1RB1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_1RE1RB_1RA1RB_1LB1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10383_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LD_0RB0LE_1LA0RD_1RE---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10383_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LD_1RE1LF_0RF1LB_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LD0RD_1LE1RF_0LF1RB_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_10383_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_1LB0LA_---1LA_0RA1RC_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_1RB0RA_---1RA_0LA1LC_0RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10383_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0RD_1RF0RB_---0LD_1RG1RC_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10383_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0RE---_1LC1LB_1RE1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0LE---_1RC1RB_1LE1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10383_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0RE---_1LC1LB_1RE1RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0LE---_1RC1RB_1LE1LB_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10383_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0RE---_1LC1LG_1RE1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0LE---_1RC1RG_1LE1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10383_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0RE---_0LA1LC_0RE1RB_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0LE---_0RA1RC_0LE1LB_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
