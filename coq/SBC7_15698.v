(* SBC7_15698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_00 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA0LG_1LC0RF_1RA0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_01 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RE_0LA1LG_0RF1RB_1RA0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15698_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0LG_1LE0RF_1LF---_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0RG_1RE0LF_1RF---_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15698_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15698_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_15698_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LA_0LF---_0LA1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RA_0RF---_0RA1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15698_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LB_0LF---_1LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RB_0RF---_1RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15698_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RE_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_15698_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD1RG_1LE1RB_0LF---_0LA1RA_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD1LG_1RE1LB_0RF---_0RA1LA_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD0LE_0LA0RB_0RF---_1LE1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD0RE_0LA0RB_1LF0RG_1RF0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1LE_0LA0RB_0RE1RF_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1LE_0LA0RB_0RE1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1LE_0LA0RB_0RF---_---1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15698_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1LE_0LA0RB_0RF---_1RG0LE_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
