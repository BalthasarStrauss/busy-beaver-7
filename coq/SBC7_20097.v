(* SBC7_20097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_00 : ~halts (TM_from_str "1RB1RC_0RC1LF_0LD1RA_0RE0LB_1LF0RG_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20097_01 : ~halts (TM_from_str "1RB1RC_0RC1RB_0LD1RC_0RE1LE_1LF0RB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_0RD1LC_0LE1RE_1RF0LB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_02 : ~halts (TM_from_str "1RB1RC_0RC1RC_1LD1RG_0LA0RE_0RC0LF_0LB---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20097_03 : ~halts (TM_from_str "1RB1RC_0RC1RD_0RD0LF_1RE0RG_1LC1RC_1LA1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20097_04 : ~halts (TM_from_str "1RB1RC_0RC1RD_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_05 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RG_0LA0RE_0RC0LF_0LB---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_20097_06 : ~halts (TM_from_str "1RB1RC_0RC1RD_1RD0LE_1LE1LA_0LF0RF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LD_1LD0RE_1RE1RA_0RF0LF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G D [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_07 : ~halts (TM_from_str "1RB1RC_0RC1RF_0LD1RG_0RE0LB_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20097_08 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RD_0LE1LG_0RA0LC_1RC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20097_09 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD0RB_1LE1RE_1LA0LD_0LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1RE0LE_0RF1LC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_11 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1RE0LE_0RF1LC_1LD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20097_12 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD0LD_1LE0LG_0LF0RF_0LA0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20097_13 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20097_14 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RD_0LE0LF_1RB1LC_0RA0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LA0RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
