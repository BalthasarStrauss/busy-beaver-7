(* SBC7_20388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20388_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF1LD_0RB0RA_1RF1LC_1LA1RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20388_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LA0LB_1RF0LB_0LF1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20388_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LA0LB_1RF0LB_0LF1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20388_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LE0RA_0RF0LD_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20388_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LE0RA_0RF0LD_1RD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20388_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LE0RF_0RF0LD_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20388_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1RA1LD_1RF---_0LC0RC_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20388_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1RA1LD_1RF---_1LD0RC_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20388_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20388_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20388_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20388_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LB---_0RA1LF_1RF0RB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20388_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA1LD_0LE---_0LB1RF_1LF0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA1RD_0RE---_0RB1LF_1RF0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_20388_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_20388_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
