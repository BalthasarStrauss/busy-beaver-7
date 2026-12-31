(* SBC7_18781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18781_01 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC0LD_1LA---_1RF0RE_1LA0RG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18781_02 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC0LD_1LA0RG_1RD0RF_1RD---_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_03 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RE0LD_1RC1LE_0LA0RF_1LA1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_0LE0RD_1LC1RE_0RA0LF_1RA1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_18781_04 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LC_1LE0LA_0RF0RE_0LG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RC_1RE0RA_0LF0LE_0RG1LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_18781_05 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RE1LD_0LE---_1RF0LA_0RA1RF_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18781_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1LB_0RG0RE_1RC0LF_1RF0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE0LD_0RE1LA_1RF1LB_0RB1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE0RD_0LE1RA_1LF1RB_0LB1LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18781_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0RD_0LE1LD_0LF0LA_1LC---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18781_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0RD_0LE1LD_1LF---_1RA0LG_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RE0LA_0RF0LB_0LA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_13 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RE0LA_0RF0LB_0LG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18781_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1RD_---1RE_1LF0RA_1RE0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
