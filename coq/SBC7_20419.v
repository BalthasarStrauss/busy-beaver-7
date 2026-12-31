(* SBC7_20419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20419_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LF1RB_0RC0LE_1LB0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20419_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LF1RB_0RC0LE_1LB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20419_02 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_1RC1RE_0RC1LF_1LD0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20419_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_1RE0LD_0LF0RB_1LB1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20419_04 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RF_1LB0LE_0LE1LD_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20419_05 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RF_1LB0LE_0LE1LD_---0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20419_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RF_1LB0LE_0LE1LD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20419_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0RA_1LE---_0RC0RF_0LA0LG_1LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20419_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RG_0LE---_0LD1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20419_09 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RG_0LE---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20419_10 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RG_0RE---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20419_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0RA_0RE1RE_1LB0LE_0RC1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20419_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0RA_1RC1LE_0LA0LD_0RC1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20419_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD1LC_1LE1LD_1RB0LB_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD1RC_1RE1RD_1LB0RB_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20419_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_0LE1LE_1LB0LE_0RC1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
