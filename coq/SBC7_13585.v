(* SBC7_13585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RE_0RA0RF_1RG0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_03 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13585_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13585_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RG_1RB1RF_---0RD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13585_07 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB0RA_0LA1LE_0RF0LF_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RB0LA_0RA1RE_0LF0RF_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13585_08 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB1LE_0RE0LC_1LG0RF_0LD0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13585_09 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB1LE_0RE0LC_1LG0RF_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13585_10 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB1LE_0RG0RC_---0LF_0RA1LG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13585_11 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB1RF_---0LE_0LF1LE_0RG1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13585_12 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0LG_0LF1LE_0RA0LD_1LA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD0RG_0RF1RE_0LA0RD_1RA0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13585_13 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0RF_1RB0LE_1LD1LC_0RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_13585_14 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1LF_0LE0LA_1LB1LD_---0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1RF_0RE0RA_1RB1RD_---0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.
