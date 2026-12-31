(* SBC7_12597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12597_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RE1RD_0RE0LC_1LF1RA_0LA---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12597_01 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LE0RD_1LF0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0RE0LD_1RF0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12597_02 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RG1LD_1RE0RC_---0LB_0LC1LB_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LG1RD_1LE0LC_---0RB_0RC1RB_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12597_03 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RG_1RE0RC_0RF1LD_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12597_04 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD---_1LA1RE_0LF0RG_0LC1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD---_1RA1LE_0RF0LG_0RC1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12597_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LB1LD_0LE0RF_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RB1RD_0RE0LF_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12597_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG0RF_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG0LF_1LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12597_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RE_1RG1RB_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12597_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1RC_1RF---_0RA0RG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12597_09 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RG_1LA0RA_0RG0LF_0RC1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12597_10 : ~halts (TM_from_str "1RB0LE_0LC---_1LG1RD_1RE0RB_0LF0RF_0RC1RF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12597_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_1LF1RD_1LA0LG_1LD0RA_0RE1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1RF1LD_1RA0RG_1RD0LA_0LE1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12597_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12597_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RE1RD_0LA0RE_0RF0RG_1LB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12597_14 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LD0RB_1LA0LD_1RF0LB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RD0LB_1RA0RD_1LF0RB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
