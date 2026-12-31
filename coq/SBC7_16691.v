(* SBC7_16691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16691_00 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16691_01 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LF_0RF---_0RA1LG_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16691_02 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LF_1RF---_0RA1LG_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_16691_03 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LF_1RF---_0RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_16691_04 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LF_1RF---_0RA1RG_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16691_05 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LG_0RF0RE_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16691_06 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0RG_1RF---_0RA1LB_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16691_07 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1LG_1RF---_0RA0RE_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16691_08 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1RB_0RF---_0RA0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16691_09 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1RD_0RF---_0RA1LG_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16691_10 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1RG_0RF---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16691_11 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE1RB_1LB---_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16691_12 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE1RB_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16691_13 : ~halts (TM_from_str "1RB1RC_0LC0RE_---1LD_0LE0LE_1LF1RG_1LA0LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_---1RD_0RE0RE_1RF1LG_1RA0RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16691_14 : ~halts (TM_from_str "1RB1RC_0LC0RE_---1LD_0LE0RC_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_---1RD_0RE0LC_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
