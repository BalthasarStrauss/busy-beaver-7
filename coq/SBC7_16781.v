(* SBC7_16781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16781_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD0LD_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16781_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD0LD_0RE0LA_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16781_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD0RC_0RE1LF_1LA---_0LG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_0RD0LC_0LE1RF_1RA---_0RG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_16781_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE0LB_1RB0LB_1RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16781_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LA0LD_0LE1LF_1LA---_1LG0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1RA0RD_0RE1RF_1RA---_1RG0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16781_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LA0LD_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16781_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LA0LD_0RE1LF_0RC---_0LG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1RA0RD_0LE1RF_0LC---_0RG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0RE1LB_0LB0LE_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0RE1LB_0LB0RC_1LD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0RE1LB_0LB0RG_0RC1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LB1LC_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_11 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LB1LC_0RG0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_12 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LD0RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_13 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF0RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16781_14 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF1LC_0RC0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
