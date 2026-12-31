(* SBC7_20084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20084_00 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LE1RD_0LA---_1RG0RF_1LB1RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20084_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LE1RD_0LE---_1RG0RF_1LB1RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20084_02 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RA1LD_1LB0LE_1RC1LF_0LG---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_0LA1RD_1RB0RE_1LC1RF_0RG---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20084_03 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RA1LD_1LB0LE_1RC1LF_0LG---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_0LA1RD_1RB0RE_1LC1RF_0RG---_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_20084_04 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_0RG1RD_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_20084_05 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1LG0RD_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_20084_06 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG0RD_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_20084_07 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG0RD_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_20084_08 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_20084_09 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RD_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_20084_10 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RG_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20084_11 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RB1LD_0RB0LG_1RF---_1RC0RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20084_12 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_0RB0LG_1RF---_1LD0RD_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20084_13 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RF1RD_1LB---_0RD0LD_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20084_14 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RF1RD_1LB---_0RD0LD_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
