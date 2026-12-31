(* SBC7_16539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=00110 d1=01110 d1a=01 *)
Lemma sbc7_16539_00 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RC0LD_0LE1LF_1LB0LE_0RA0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RA_1LC0RD_0RE1RF_1RB0RE_0LA0LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E A [0] [0] [0;0;1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16539_01 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD1LA_1RE1RE_1LB1RF_1LF0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD1RA_1LE1LE_1RB1LF_1RF0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16539_02 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RD1LA_1RE0RC_1LC0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16539_03 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RD1LA_1RE0RC_1LC0RF_1RG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16539_04 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE0LD_1RC1LE_0LA0RF_0LD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RC_0LE0RD_1LC1RE_0RA0LF_0RD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16539_05 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RE0LD_0RB1LF_1LE0RF_0LA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RC_1LE0RD_0LB1RF_1RE0LF_0RA0LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16539_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_1RE0RD_0RF0RA_1RB0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA0RC_1LE0LD_0LF0LA_1LB0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16539_07 : ~halts (TM_from_str "1RB1LG_1LC0LE_---0LD_1RA1RE_0LF0RD_1RD1LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_---0RD_1LA1LE_0RF0LD_1LD1RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16539_08 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LA1LD_1LA0LC_1LC1RF_0RC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_0RA1RD_1RA0RC_1RC1LF_0LC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_16539_09 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LC_1LA1LG_1RF0RE_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RC_1RA1RG_1LF0LE_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16539_10 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16539_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LA1LD_0LE0LC_1LF---_1RA1RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RA1RD_0RE0RC_1RF---_1LA1LA_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16539_12 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16539_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LA1RD_0RE0LC_1LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RA1LD_0LE0RC_1RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16539_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LD0RD_0LE1RD_1RA1LF_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RD0LD_0RE1LD_1LA1RF_1RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
