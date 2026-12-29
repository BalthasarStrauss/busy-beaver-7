(* BSIM7_2261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13505627711 ops=12018936 p=12 *)
Lemma bsim_2261_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF1RD_0LF0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 12018952). vm_cast_no_check (eq_refl (Some true)). Qed.
