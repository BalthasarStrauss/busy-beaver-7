(* SBC7_18902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_00 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RB1LD_0LE0RF_1RC0LC_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18902_01 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RA1RD_0RB0LA_1RG0LF_1LE1RF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18902_02 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF0RD_0LB1RA_0LF1LE_1RG1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_03 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF1LD_1LE0RE_0LC0LG_0RD0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LF1RD_1RE0LE_0RC0RG_0LD0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_04 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RE0LD_1LE0LG_1LF0RF_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0LE0RD_1RE0RG_1RF0LF_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_05 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RE0LD_1LE1LG_1LF0RF_1LA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0LE0RD_1RE1RG_1RF0LF_1RA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_06 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RE0LD_1LE0LB_1LF0RF_1LA1RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LE0RD_1RE0RB_1RF0LF_1RA1LC_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18902_07 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LC1LD_1RA1LE_---0LF_0LB0LG_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1RC1RD_1LA1RE_---0RF_0RB0RG_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_18902_08 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RD1RC_1LE1RG_0LF---_1LA0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18902_09 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RE0LD_1LE1RD_1RF0LF_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_10 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18902_11 : ~halts (TM_from_str "1RB0RC_1LA0RC_1RE1LD_0LE1LG_0LF1RG_0RB1LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_12 : ~halts (TM_from_str "1RB0RC_1LA0RD_0LF0RB_0RE0RG_1LC1RF_1RD0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18902_13 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RA1LD_1RE0LF_0RA1LD_0RC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C D [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18902_14 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
