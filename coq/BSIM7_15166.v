(* BSIM7_15166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188640716 ops=26169007 p=12 *)
Lemma bsim_15166_00 : halts (TM_from_str "1RB1LD_1LC0RD_1RA1LC_1RE1LD_---1RF_0RA0LG_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.
