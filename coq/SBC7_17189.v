(* SBC7_17189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17189_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_---0RA_1RF1LC_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RG_---0LA_1LF1RC_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17189_01 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_0LF0RA_0LB1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RG_0RF0LA_0RB1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17189_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LA1LG_0RB1RE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [1] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17189_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1RD1LD_0RG---_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17189_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1RD1LD_0RG---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17189_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE1LA_1RA1LE_1RE0RB_0RG0LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17189_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE1LA_1RA1LE_1RE0RB_1LC0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17189_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LF0RB_0RE0LF_1RC0RE_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17189_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0LD_0RE0LB_1RA0LF_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17189_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0LD_0RE0LB_1RA0RE_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17189_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0LD_0RE0LB_1RA1LG_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17189_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0RB_1RE0LG_1LA0LB_0LE0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E B [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17189_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17189_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1LA_0LA1RC_1LA0RG_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17189_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE1LA_0LA1RC_1LD0RG_1RB0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
