(* SBC7_16278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16278_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LG_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RG_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_16278_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LC_1LE---_1RB0LF_1LG0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD1RC_1RE---_1LB0RF_1RG0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16278_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LC_1LE1RG_1RB0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD1RC_1RE1LG_1LB0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_16278_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LE0RD_1LA0RC_0LD0RE_1RA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RE0LD_1RA0LC_0RD0LE_1LA1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16278_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LF1LD_1LE---_0LB0RA_1RG0LD_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RF1RD_1RE---_0RB0LA_1LG0RD_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16278_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LG1RD_0LE1RE_1LB0LC_0LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RG1LD_0RE1LE_1RB0RC_0RA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16278_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_0LE0RC_1RC0LC_1RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16278_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_0LE0RC_1RC0LC_1RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16278_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_0RB1LA_1RC0RD_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16278_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_0RB1LA_1RC0RD_1RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16278_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_1LC0LB_1RB0RG_1RE0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16278_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_1LC0LB_1RB0RG_1RE0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16278_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_1LC0LD_1RB0RG_1RE0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16278_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RB1LD_1LE---_0LB0LG_1RB1LA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LB1RD_1RE---_0RB0RG_1LB1RA_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16278_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RB1LD_1LE---_0LB0LG_1RB1LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LB1RD_1RE---_0RB0RG_1LB1RF_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
