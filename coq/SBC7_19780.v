(* SBC7_19780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19780_00 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RB1RD_0RF0RC_0LA1RD_---0RG_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19780_01 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LE0LD_0LE---_1RF0LB_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1RE0RD_0RE---_1LF0RB_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19780_02 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LE0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1RE0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19780_03 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_0LD0LF_0LG0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_0RD0RF_0RG0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19780_04 : ~halts (TM_from_str "1RB1LE_1LC1LC_0RE0RD_1RC1LD_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_0LE0LD_1LC1RD_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19780_05 : ~halts (TM_from_str "1RB1LE_1LC1LC_1LA0RD_1RC1LD_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19780_06 : ~halts (TM_from_str "1RB1LE_1LC1LC_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19780_07 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19780_08 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RD1RC_0LA1RF_0RG1LF_1RG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19780_09 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RE1LD_0LC1RF_0RD1RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19780_10 : ~halts (TM_from_str "1RB1LE_1LC1LD_0RA0LD_1LE1RC_1LF0LG_1LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0LA0RD_1RE1LC_1RF0RG_1RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19780_11 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA0LC_0RC0RE_0LB1RF_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA0RC_0LC0LE_0RB1LF_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19780_12 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA0LD_0RE0RF_0LC0LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA0RD_0LE0LF_0RC0RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19780_13 : ~halts (TM_from_str "1RB1LE_1LC1LF_---0LD_1RE1RE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---0RD_1LE1LE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19780_14 : ~halts (TM_from_str "1RB1LE_1LC1LF_---0RD_0LF0LE_1LD1LC_1LA0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---0LD_0RF0RE_1RD1RC_1RA0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
