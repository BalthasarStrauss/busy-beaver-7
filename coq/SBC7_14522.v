(* SBC7_14522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14522_00 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD0RF_0LA0LE_1RF1LD_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14522_01 : ~halts (TM_from_str "1RB0RA_1RC0LC_0RD0LE_0RE1RD_0LF0RC_1LG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14522_02 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RG_1LE0LD_0LF1LG_0LG---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14522_03 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RG_1LE0LD_1LF1LG_1RG---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14522_04 : ~halts (TM_from_str "1RB0RA_1RC0LC_1RD0RG_0LE0LA_0LB0RF_1LE0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14522_05 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RE_1LG1RE_0RF1LD_---1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LE_1RG1LE_0LF1RD_---1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G G C [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14522_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LC0RD_0RG1LE_0LF0RD_1RG1LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A D [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14522_07 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LE0LE_1RB0LF_1LG1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RE0RE_1LB0RF_1RG1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14522_08 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RE_0LF0RE_0RG1LD_1RG1LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D A E [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14522_09 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0LF_1LB0LA_1RC0LC_1RD0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14522_10 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1LE_0LC---_1RA1RF_0RG1LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14522_11 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1LD_1LE0LA_---1LF_1LB1LD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD1RD_1RE0RA_---1RF_1RB1RD_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14522_12 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RE_1LE0LA_---1LF_1LB1LD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD1LE_1RE0RA_---1RF_1RB1RD_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14522_13 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_1LE1LC_0LF0LD_1LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RC_1RE1RC_0RF0RD_1RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14522_14 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1LE_0LA0LC_0RF1RG_1LA0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.
