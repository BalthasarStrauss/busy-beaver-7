(* SBC7_17223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1RE0LF_0LA0RA_1LD1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD0LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD1RE_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17223_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0LA_1LE0RA_1LF0LD_1LA1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_0LD0RA_1RE0LA_1RF0RD_1RA1RE_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17223_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_0RE1LG_1LF---_1RF0LD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17223_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_1RE1LG_1LA---_0RF0LD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17223_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_1RE1LG_1LA---_1RF0LD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17223_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_1RE1LG_1LA---_1RG0LD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD1LE_0LE---_1LF0RA_1RE0LC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17223_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LE_0RD1RC_1LB1LF_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17223_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17223_13 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17223_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
