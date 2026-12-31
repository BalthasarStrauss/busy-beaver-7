(* SBC7_18736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18736_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0RB_1RF1RE_0LA---_0RG1LC_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18736_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RA_0LG0LE_---0LF_0RC1RD_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=001 *)
Lemma sbc7_18736_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD---_1LE1LA_1LA0LE_1LE0RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD---_1RE1RA_1RA0RE_1RE0LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18736_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RG_1LE0RA_1RA1LE_0RD1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18736_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RG_1LE0RA_1RA1LE_0RD1LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18736_05 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LA_1LE---_1RG1RC_0RG0RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=00 d1=01 d1a=011 *)
Lemma sbc7_18736_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD---_1RG1LE_1LD0LF_1RD0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [0;0] [0;1] [1;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18736_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RE_---1RE_1RF1LA_0LE0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18736_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1LD0LE_1LA1RC_1RF1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18736_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE1RG_0LF---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18736_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE1RG_1LA---_1LA1RE_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18736_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE1RG_1LA---_1LA1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18736_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1LE---_0LA0LC_0LE1LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18736_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1LE---_0LA1RB_0LE1LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18736_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_0RE0LD_0LF1LB_1LD---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
