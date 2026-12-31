(* SBC7_13352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LF_0LC0RF_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RF_0RC0LF_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LF_0LC1LF_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RF_0RC1RF_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LF_0LC1RD_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RF_0RC1LD_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC0LF_0RE---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC0RF_0LE---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_04 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC0LF_1RD---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC0RF_1LD---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC1LF_0LA---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC1RF_0RA---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC1LF_0LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC1RF_0RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LG_0LC1LF_0RD---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RG_0RC1RF_0LD---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_13352_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RF_0LF0RD_0RG1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13352_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RF_1LA0RB_0RE0LF_0LG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RG_1LA0LF_0LC1LC_0LB0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1LG_1RA0RF_0RC1RC_0RB0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_11 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0LG_0LB1RE_0RF---_1LG0RD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0RD0RG_0RB1LE_0LF---_1RG0LD_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13352_12 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0RF_0LG1LE_---0RC_1LG0RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0RD0LF_0RG1RE_---0LC_1RG0LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F G [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_13 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13352_14 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
