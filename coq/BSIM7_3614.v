(* BSIM7_3614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64182843448592 ops=39613451 p=12 *)
Lemma bsim_3614_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD0LF_1LE1LG_0LA1LD_0RA0LC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39613467). vm_cast_no_check (eq_refl (Some true)). Qed.
