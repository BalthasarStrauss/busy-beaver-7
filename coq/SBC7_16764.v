(* SBC7_16764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16764_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_---0LB_0LE1RF_1LF0RB_0LB0RG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---0RB_0RE1LF_1RF0LB_0RB0LG_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_16764_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA0RB_1RA0LE_1RF0LB_1RF0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A C [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16764_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RA1LB_0LC1LE_1RF---_1LC0RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0LA1RB_0RC1RE_1LF---_1RC0LG_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_16764_03 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RB1RD_1LE0RA_1LF0LE_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0LB1LD_1RE0LA_1RF0RE_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16764_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RD0LB_1LE0RG_0LF---_1RA0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16764_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RD0LB_1LE0RG_0LF---_1RA0LB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16764_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RD0LB_1LE0RG_0LF---_1RA0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16764_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RD0LB_1LE0RG_0LF---_1RA1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16764_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0LD_0RA1LE_1RD0LC_0LE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16764_09 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_0RG1LF_0LB0RA_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16764_10 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_0RG1LF_0LB0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16764_11 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_0RG1LF_0LB0RA_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16764_12 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_0RG1LF_0LB1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16764_13 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_0RG1LF_1LE0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16764_14 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_---0LE_1RE1LF_0LG0RA_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A A C [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
