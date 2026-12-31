(* SBC7_19405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19405_00 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RE0RB_1LF0RC_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LE0LB_1RF0LC_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19405_01 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LE0RD_1LC0RF_1RA0LA_1RB0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19405_02 : ~halts (TM_from_str "1RB1LC_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LE0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19405_03 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LE1RD_0RE0RB_1LF0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LA_1RE1LD_0LE0LB_1RF0LC_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19405_04 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LE1RD_0RE0RB_1LF0RC_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_1RE1LD_0LE0LB_1RF0LC_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19405_05 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE0LD_0RE0RG_1LF0RA_0LB1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19405_06 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE0LD_0RE0RG_1LF0RA_0LB1LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19405_07 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RD1LC_1LA0LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19405_08 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RF0LD_1RA1LD_0RB0RG_0RA0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19405_09 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RD1LC_0RA0LE_1LA0RG_1RE---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19405_10 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE0LG_1RA1RC_---0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19405_11 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE0LG_1RA1RC_0RD0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19405_12 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE1LG_1RA1RC_---0LC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19405_13 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0RE1LG_1RA1RC_---0LC_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19405_14 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_0LB0LB_1LA0RA_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
