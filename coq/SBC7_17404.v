(* SBC7_17404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17404_00 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA0RG_0RA1LE_1LF0LA_1LD---_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA0LG_0LA1RE_1RF0RA_1RD---_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17404_01 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_1RF1RE_1LA1RB_0LG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_1LF1LE_1RA1LB_0RG---_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17404_02 : ~halts (TM_from_str "1RB0LD_1LC0LE_1LA0LD_0LE---_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_1RA0RD_0RE---_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17404_03 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LE1RA_1LB0RC_0RF---_0LA1RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RE1LA_1RB0LC_0LF---_0RA1LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17404_04 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA0RG_0RC---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA0LG_0LC---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17404_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA0LG_1RB0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA0RG_1LB0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17404_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RA1LD_1RB1LE_0LF0LG_1RF1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_1LA1RD_1LB1RE_0RF0RG_1LF1LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17404_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LC_1RF0RE_1RB1LF_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RC_1LF0LE_1LB1RF_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17404_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LG_1RB1LF_1RB0LB_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA1RG_1LB1RF_1LB0RB_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17404_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_0LC1LE_1LB0RA_0RG1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0LD_0RC1RE_1RB0LA_0LG1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17404_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LB_1LA0RA_---0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RB_1RA0LA_---0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17404_11 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RC_0RC---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LC_0LC---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17404_12 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF0RA_1LE1LC_1LB1LD_1RA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0RF0LA_1RE1RC_1RB1RD_1LA---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17404_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LB_0LC1LF_0LA1LE_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1RB_0RC1RF_0RA1RE_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17404_14 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1LA0RE_0RF1LG_1RD---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_0RA0LF_1RA0LE_0LF1RG_1LD---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
