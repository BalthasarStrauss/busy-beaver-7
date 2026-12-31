(* SBC7_14925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14925_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE0LD_1RA0LB_0LA0RF_1RC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14925_01 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RG_1RE1RF_0RA0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14925_02 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RG_1RE1RF_0RA0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_14925_03 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0RA1RF_1LF0LB_1RD0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_14925_04 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0RA1RG_1LF0LB_1RD---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_14925_05 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0RA1RG_1LF0LB_1RD---_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14925_06 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD0LD_0LE1LC_1RE1RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14925_07 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD0RD_0LE1LC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14925_08 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RB0LD_1LE1RG_1RF0LG_---1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_0LB0RD_1RE1LG_1LF0RG_---1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14925_09 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RD1LD_1RA0LF_1LF0LC_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_0LD1RD_1LA0RF_1RF0RC_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14925_10 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RG1LD_1RA0LF_1LF1RA_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_0LG1RD_1LA0RF_1RF1LA_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14925_11 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14925_12 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14925_13 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LF1LD_1RE0LG_0LB0RC_1LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RF1RD_1LE0RG_0RB0LC_1RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14925_14 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LD_0LE1LC_1RE1RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
