(* SBC7_17705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17705_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0LF_1RB1LA_1LE0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC0RF_1LB1RA_1RE0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_17705_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA1LG_0RF0LC_1RA1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0LA1RG_0LF0RC_1LA1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17705_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1RD_---0LE_1RG1LF_1LA1RB_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1LD_---0RE_1LG1RF_1RA1LB_0LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17705_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1LG_1RB0LD_1RB1LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_1RE1RG_1LB0RD_1LB1RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17705_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA1LB_1RG0RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA1RB_1LG0LC_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17705_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA1LB_1RG0RF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA1RB_1LG0LF_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17705_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RA1LD_1RE---_1LG0LF_0LC1LE_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LA1RD_1LE---_1RG0RF_0RC1RE_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17705_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_1LA0RF_1RE1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_1RA0LF_1LE1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17705_08 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RD0RD_---1RE_0LF0RG_1LB1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_0LD0LD_---1LE_0RF0LG_1RB1RF_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17705_09 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RG0LD_0LE---_1LA0RC_0LC1RE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_0LG0RD_0RE---_1RA0LC_0RC1LE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17705_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RG0LD_1LA1LF_1RB0RE_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_0LG0RD_1RA1RF_1LB0LE_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17705_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1LD_1LE1LG_1RB0LD_0LG1RF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_---1RD_1RE1RG_1LB0RD_0RG1LF_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17705_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_0LB0RD_1LA1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_0RB0LD_1RA1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17705_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_0LE1LG_0RA---_1LB0RD_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_0RE1RG_0LA---_1RB0LD_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17705_14 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RE_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LE_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
