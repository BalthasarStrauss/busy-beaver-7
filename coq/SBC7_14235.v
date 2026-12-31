(* SBC7_14235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14235_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14235_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14235_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA---_1RB1LA_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RA---_1LB1RA_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14235_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA---_1RB1LE_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RA---_1LB1RE_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14235_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LE---_1RB1LA_1LE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RE---_1LB1RA_1RE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_14235_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0LE0RC_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_0RE0LC_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [1;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;1;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14235_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0LE1RA_1LA1RC_1LE0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_0RE1LA_1RA1LC_1RE0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14235_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0LE1RA_1LA1RC_1LE0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_0RE1LA_1RA1LC_1RE0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14235_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0RE0LG_1LA0LE_1LE1RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_0LE0RG_1RA0RE_1RE1LG_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14235_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LA1RD_---0RE_1LC1RG_0RE1LC_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14235_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LA1RD_0LB0LE_---1RF_0RG0RD_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14235_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LA1RD_0RE0LC_1LC1RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14235_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LA1RD_0RE0LC_1LC1RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14235_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LB0LD_1LE0RA_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RB0RD_1RE0LA_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14235_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LB_1LE---_1RF1LG_0LE1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RB_1RE---_1LF1RG_0RE1LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
