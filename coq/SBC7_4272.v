(* SBC7_4272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4272_00 : ~halts (TM_from_str "1RB0LG_0LC0LC_1RF1LD_1LE0RF_1LB0LA_0RD1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RC_1LF1RD_1RE0LF_1RB0RA_0LD1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_4272_01 : ~halts (TM_from_str "1RB0LG_0LC0LD_0LF1LD_0RE0LB_1RA0RD_1RG---_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4272_02 : ~halts (TM_from_str "1RB0LG_0LC0LD_0RG1RD_0RE0RC_1LF1RA_0LA---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4272_03 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LA1RD_0LE1LF_0LA0RF_1RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RD_1RA1LD_0RE1RF_0RA0LF_1LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4272_04 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LE0RD_0LE1LB_0RF1LA_1RC0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RD_1RE0LD_0RE1RB_0LF1RA_1LC0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4272_05 : ~halts (TM_from_str "1RB0LG_0LC0LD_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4272_06 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LA0RD_1LA0RF_1RC0RF_1RD1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0RA0LD_1RA0LF_1LC0LF_1LD1RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4272_07 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LA0RD_1RE---_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4272_08 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LA1RD_1RE1LF_1LB1LC_---0RC_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0RA1LD_1LE1RF_1RB1RC_---0LC_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4272_09 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RA1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LA1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4272_10 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LF0RD_1RE---_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4272_11 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LA0RD_1LA1LB_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RA0LD_1RA1RB_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4272_12 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LA0RD_1LA1LB_0LA0RF_1RC1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RA0LD_1RA1RB_0RA0LF_1LC1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4272_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LE0RD_1RE---_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4272_14 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LF1LD_1LE1LG_0LB---_0RD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RF1RD_1RE1RG_0RB---_0LD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
