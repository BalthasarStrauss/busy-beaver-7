(* SBC7_16325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16325_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1RE1LD_0LF0RA_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16325_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD0RF_1LA1RD_0RF1RC_0RC0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [1] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011110 d1=011011 d1a=- *)
Lemma sbc7_16325_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD---_1LE0RF_0LF0RB_1RA0LA_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16325_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0LB_1LE1RA_0LF1RF_0LA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16325_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0LB_1LE1RA_0LF1RF_0LG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16325_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0LF_1LE0RG_0RC1RF_1LA0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16325_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0RA_1LE0LA_1LF---_1LB0LB_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16325_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0RD_1LE1RA_1LF1RF_1RC0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16325_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0RD_1LE1RA_1LF1RF_1RC0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16325_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1LB_1LE1RA_0LF1RE_0LA0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16325_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1LF_1LE1RB_0LA1RF_0RB0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16325_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LA1LA_1LF0LG_1RF0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_0RA1RA_1RF0RG_1LF0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16325_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LA1LA_1LF0RG_1RF0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_0RA1RA_1RF0LG_1LF0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16325_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LA1LA_1LF0RG_1RF0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_0RA1RA_1RF0LG_1LF0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16325_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0RB1LA_0RE0LF_1LA0RD_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
