(* SBC7_13492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13492_00 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LD_0LE0LF_1RA---_1LG0RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_13492_01 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LD_0LE0RF_1RA1RG_0RE0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_13492_02 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LE_1RA0RF_1LB0RB_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B C F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13492_03 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1RB_0LB1LE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13492_04 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1RB_0LB1LE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13492_05 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LF_0LE0RA_0RG1LA_0RA1RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13492_06 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LG_1LE0LB_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RG_1RE0RB_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13492_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0RC_1RE0RF_1LD1RG_---1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13492_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LA_1RE0RB_1RF1RG_0RC1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13492_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LA_1RE0RF_1LD1RG_---1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13492_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RE0LA_0RF0LC_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13492_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RE0LA_0RF0LE_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13492_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RE0LA_0RF1LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13492_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LG_1RE0LA_0RF---_1RB0RE_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13492_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LG_1RE0LA_0RF---_1RB0RG_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
