(* SBC7_17609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17609_00 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RA0RD_1RE0LG_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0LA0LD_1LE0RG_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17609_01 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE0RD_1RE1LB_1LA1RC_1LD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1RE0LD_1LE1RB_1RA1LC_1RD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17609_02 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RF1LD_1LE1LG_1LA0RB_1RA0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LF1RD_1RE1RG_1RA0LB_1LA0RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17609_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0RA_1LA1LG_1LE0LG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE0LA_1RA1RG_1RE0RG_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17609_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1LB_1LF0RC_0LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0LB_0LE1RB_1RF0LC_0RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E G C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17609_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG0RE_1LF---_0LC0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG0LE_1RF---_0RC0LA_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17609_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LA0RG_1LB0RD_0LD1LB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1RD_1RA0LG_1RB0LD_0RD1RB_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17609_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LA0RG_1LF0RD_0LD1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1RD_1RA0LG_1RF0LD_0RD1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17609_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA1LD_1LA0RC_1LB0RD_0LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA1RD_1RA0LC_1RB0LD_0RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17609_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17609_10 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LG1LD_1LA0RC_1LB0RD_0LD1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RG1RD_1RA0LC_1RB0LD_0RD1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17609_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0LD_0RC0RD_1RC1LB_0LG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0RD_0LC0LD_1LC1RB_0RG---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17609_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RB1RD_0LE---_1RF1LA_1LG0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1LB1LD_0RE---_1LF1RA_1RG0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17609_13 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0LD_1RE---_1LA0LC_1LE1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RA0RD_1LE---_1RA0RC_1RE1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17609_14 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0LD_1LE---_1RF0LG_1LC0RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LE0RD_1RE---_1LF0RG_1RC0LB_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
