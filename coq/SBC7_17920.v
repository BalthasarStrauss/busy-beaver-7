(* SBC7_17920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_17920_00 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LG_1RF0LE_1LC1LE_0RC0RA_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RG_1LF0RE_1RC1RE_0LC0LA_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17920_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RE_0RG0LE_0LD1LF_1LG1LA_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD0LE_0LG0RE_0RD1RF_1RG1RA_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17920_02 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_0LA0LE_0RA1LF_1LG1LE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD0LF_0RA0RE_0LA1RF_1RG1RE_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17920_03 : ~halts (TM_from_str "1RB0RD_1RC0LA_0LB1LA_1RE0LG_1RF---_1LD0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RA_0RB1RA_1LE0RG_1LF---_1RD0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17920_04 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0LD_0LB1RE_1LB1RC_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA0RD_0RB1LE_1RB1LC_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17920_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0LD_0LB1RE_1LB1RC_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA0RD_0RB1LE_1RB1LC_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17920_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1LE_1RE0LF_1LD0LG_1LE---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1RE_1LE0RF_1RD0RG_1RE---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17920_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1LE_1RE0LF_1LD0LG_1LE---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1RE_1LE0RF_1RD0RG_1RE---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17920_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1RG_1RE0LF_1LD0LG_1LE---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1LG_1LE0RF_1RD0RG_1RE---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17920_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1RG_1RE0LF_1LD0LG_1LE---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1LG_1LE0RF_1RD0RG_1RE---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17920_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0LE_1RB0LE_1LF1LC_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0RE_1LB0RE_1RF1RC_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17920_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB1LE_1RE0LF_1LD0LG_1LE---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB1RE_1LE0RF_1RD0RG_1RE---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17920_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB1LE_1RE0LF_1LD0LG_1LE---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB1RE_1LE0RF_1RD0RG_1RE---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17920_13 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB1RG_1RE0LF_1LD0LG_1LE---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB1LG_1LE0RF_1RD0RG_1RE---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17920_14 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA---_0RB0LE_1LF1LE_1RA1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA---_0LB0RE_1RF1RE_1LA1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
