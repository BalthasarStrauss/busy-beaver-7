(* SBC7_15662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15662_00 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LD0RB_---1LE_1LB1LF_0LA0RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RG_1RD0LB_---1RE_1RB1RF_0RA0LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15662_01 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RE_1LA1RD_0RF0LC_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15662_02 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RE_1LA1RD_0RF0LC_0LA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15662_03 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RE_1LA1RD_0RF0LC_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15662_04 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0RF_0LE0LE_0LG1LA_0RA0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15662_05 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1LA_---0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1RA_---0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15662_06 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LC_0RE0LE_1LF0LA_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15662_07 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LC_0RE0LE_1LF1LA_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15662_08 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LF_1RE1RA_1LA1RG_0LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15662_09 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LF_1RE1RA_1LC1RG_0LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15662_10 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD0LF_1RE1RA_1LD1RG_0LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15662_11 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0LE_1LE1RB_0LB0RF_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15662_12 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RC_0LE1RG_1RF0LE_1LF0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15662_13 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RC_1LE1RF_0LB0RF_1RA0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15662_14 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RC_1LE1RG_0LB0RF_---0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
