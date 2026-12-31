(* SBC7_14198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14198_00 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_0RA0LE_1LA1LG_0LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_0LA0RE_1RA1RG_0RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14198_01 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_0RA0LE_1LA1LG_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_0LA0RE_1RA1RG_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14198_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_1RC0LE_1LA0LG_0LD0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_1LC0RE_1RA0RG_0RD0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14198_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_1RC0LE_1LA1LG_0LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_1LC0RE_1RA1RG_0RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14198_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_1RC0LE_1LA1LG_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_1LC0RE_1RA1RG_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14198_05 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0LB_1LE1RF_0LA0RG_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14198_06 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0RB_1LE1RG_0LA---_0RD0LC_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14198_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RG1RD_1RE0LF_1LA---_1RG1LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14198_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LD0RC_0RE1LG_1RC1LF_0LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1RD0LC_0LE1RG_1LC1RF_0RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14198_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0LD_0LA0RC_1LA0RG_1LC---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LE0RD_0RA0LC_1RA0LG_1RC---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14198_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0LD_0LA0RC_1LA1RG_1LC---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LE0RD_0RA0LC_1RA1LG_1RC---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14198_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RF1RD_0LE---_1RA0LA_0RG1RF_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14198_12 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG0RD_1RE1RG_1LA---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14198_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG1RD_1RE0LG_0LA---_1LA1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14198_14 : ~halts (TM_from_str "1RB0LF_1LC---_0LA0LD_1RE0RC_1RF0RB_0LE0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
