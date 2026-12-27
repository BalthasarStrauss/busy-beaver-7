(* BSIM7_9336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37891607682164 ops=41874142 p=12 *)
Lemma bsim_9336_00 : halts (TM_from_str "1RB1LE_0RC1RC_1LD0RC_1RA0LF_---0LD_1LA1LG_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41874158). vm_cast_no_check (eq_refl (Some true)). Qed.
