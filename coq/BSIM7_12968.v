(* BSIM7_12968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11725185449675 ops=22240672 p=12 *)
Lemma bsim_12968_00 : halts (TM_from_str "1RB1RE_1LC1RB_0LD0LB_1LE0LF_1RA0RE_---1LG_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22240688). vm_cast_no_check (eq_refl (Some true)). Qed.
