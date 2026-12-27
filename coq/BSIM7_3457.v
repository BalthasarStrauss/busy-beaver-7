(* BSIM7_3457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4034486205286 ops=39406106 p=12 *)
Lemma bsim_3457_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LC0LD_1RF1RD_0RG---_0RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39406122). vm_cast_no_check (eq_refl (Some true)). Qed.
